/* ee-reg.c -- Handle symbolic names for the ee/dvp assembler.
   Copyright (C) 1997, 1998, 1999, 2000 Free Software Foundation.

   This file is part of GAS, the GNU Assembler.

   GAS is free software; you can redistribute it and/or modify
   it under the terms of the GNU General Public License as published by
   the Free Software Foundation; either version 2, or (at your option)
   any later version.

   GAS is distributed in the hope that it will be useful,
   but WITHOUT ANY WARRANTY; without even the implied warranty of
   MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
   GNU General Public License for more details.

   You should have received a copy of the GNU General Public License
   along with GAS; see the file COPYING.  If not, write to
   the Free Software Foundation, 59 Temple Place - Suite 330,
   Boston, MA 02111-1307, USA.  */

#include "opcode/ee-reg.h"

extern char *input_line_pointer;

static int 
validate_VF_name (name)
     char *name;
{
  char *c = name;

  if ((!c) || (!*c))
    return 0;

  while (*c && (*c!=' ') && (*c!=0x0a))
    c++;

  c--;
  if ((*c=='x') || (*c=='y') || (*c=='z') || (*c=='w'))
    return 0;

  return 1;
}

typedef	struct
{
  char	*name;
  ee_reg	*free_head;
  ee_reg	*free_tail;
  ee_reg	*alloc_head;
  ee_reg	*alloc_tail;
  int	nEntries;	/* debug */
  int	nFree;
  int	nAlloc;
  int	MaxAlloc;
  int	regType;

  /* return 0 if invalid name. called to catch names ending in x,y,z,or w for vf */
  int (*ValidateName)(char *name);
} regPool;

#define	RPTAB_GPR	0
#define	RPTAB_FPU	1
#define	RPTAB_VF	2
#define	RPTAB_VI	3

#define	MAKE_POOL(_name,_regtype,_validator)	{ \
	_name,NULL,NULL,NULL,NULL,0,0,0,0,_regtype,_validator }

static regPool regPool_GPR = MAKE_POOL("GPR register pool", MREG_GPR, NULL);
static regPool regPool_FPU = MAKE_POOL("FPU list", MREG_COP1, NULL);
static regPool regPool_VF = MAKE_POOL("VU0 fp list", MREG_COP2, validate_VF_name);
static regPool regPool_VI = MAKE_POOL("VU0 int list", MREG_COP2C, NULL);

static regPool *rpTable[4] =
{
  &regPool_GPR,
  &regPool_FPU,
  &regPool_VF,
  &regPool_VI
};

/***************************************************************************
*
* ADDED_SRS STUFF!
* input_line_pointer is really pointer to rest of file .. parse up to end of line + return AFTER modifying i_l_p!
*
****************************************************************************/

/* .getreg		<type>, <NEW_NAME>
   probably have to advance input line pointer here..
 
   given ptr to something like  "    name,"
   return nstart=n
   nend = ',' 
   return 1 on ok - 0 failure
   treat "     ," as error
   and   ",    \eol" similar
   if start on ',' skip. */

#define TK_MAX_SIZE	15

/* dump stats */

static void 
s_dump_pool (rp)
     regPool *rp;
{
  ee_reg *mr;
  int nFree = 0;
  int nAlloc = 0;
  char *s = input_line_pointer;
  int ncol = 0;

  if (!rp)
    return;

  fprintf (stderr, "dumpPool: '%s'\n", rp->name);
  fprintf (stderr, "Free:\n");

  mr = rp->free_head;
  ncol = 12;
  while (mr)
    {
      fprintf (stderr, "%-5s", mr->Name.rn.Alt0Name);
      ncol--;
      if (!ncol)
	{
	  fprintf(stderr, "\n");
	  ncol = 12;
	}
      nFree++;

      mr = mr->NextInPool;
    }
  if (ncol != 12)
    fprintf(stderr, "\n");
 
  fprintf (stderr, "Alloc:\n");
  
  mr = rp->alloc_head;
  ncol = 3;
  while (mr)
    {
      fprintf (stderr, " %-5s --> %-16s", mr->Name.rn.Alt0Name, mr->Name.rn.UserName);
      ncol--;
      if (!ncol)
	{
	  fprintf (stderr, "\n");
	  ncol = 3;
	}
      nAlloc++;
      mr = mr->NextInPool;
    }
  if (ncol != 3)
    fprintf(stderr, "\n");
  
  fprintf (stderr, "Free=%d Alloc=%d MaxAlloc=%d Total=%d\n", nFree, nAlloc, rp->MaxAlloc, rp->nEntries);

  if (((nAlloc+nFree)!=rp->nEntries) || (nAlloc!=rp->nAlloc) || (nFree!=rp->nFree))
    as_fatal ("regpool: inconsistency detected\n");

  /* better dump the named ones.. LATER */
}


/* whack list */

static void 
s_release_list (mr)
     ee_reg *mr;
{
  ee_reg	*mrn;
  while (mr)
    {
      mrn = mr->NextInPool;

      if (mr->Name.rn.UserName)	
	free (mr->Name.rn.UserName);

      mr->Name.rn.UserName = 0;
      mr->IsPooled = 0;
      mr->IsAllocd = 0;
      mr->PrevInPool = 0;
      mr->NextInPool = 0;
      mr = mrn;
    }
}

/* whack active and free lists */

static void 
s_dispose_regpool (rp)
     regPool *rp;
{
  s_release_list (rp->free_head);
  s_release_list (rp->alloc_head);
  rp->free_head = 0;
  rp->free_tail = 0;
  rp->alloc_head = 0;
  rp->alloc_tail = 0;
  rp->MaxAlloc = 0;
  rp->nEntries = 0;
  rp->nAlloc = 0;
  rp->MaxAlloc = 0;
  rp->nFree = 0;
}

/* add node after tail of free list */

static int
s_add_to_pool (rp, mr)
     regPool *rp;
     ee_reg *mr;
{
  if (!mr || !rp)
    return;

  if (mr->Name.rn.UserName)
    {
      as_fatal ("s_regpool_add: ERROR node had name\n");
      return 0;
    }
  
  if (!mr->IsPoolable)
    {
      as_fatal( "s_regpool_add: ERROR: tried to add unaddable register to pool\n");
      return 0;
    }

  if (mr->IsPooled)
    {
      as_fatal ("s_regpool_add: ERROR node already allocated \n");
      return 0;
    }

  if (!(rp->regType & mr->RegType))
    {
      fprintf (stderr, "pool : %s(%x) reg %s(%x)\n", rp->name, rp->regType, mr->Name.rn.Alt0Name, mr->RegType);
      as_fatal ("s_regpool_add: ERROR type mismatch attempting to add reg to pool\n");
      return 0;
    }
  
  if (rp->free_head)
    {
      rp->free_tail->NextInPool = mr;
      mr->PrevInPool = rp->free_tail;
      rp->free_tail = mr;
      mr->NextInPool = 0;
    }
  else
    {
      rp->free_head = rp->free_tail = mr;
      mr->PrevInPool = 0;
      mr->NextInPool = 0;
    }
  mr->IsPooled = 1;	
  rp->nFree++;
  rp->nEntries++;
  return 1;
}

/* remove node from alloc list
   put on head of free
   delete user name */

static int 
s_unalloc_reg (rp, mr)
     regPool *rp;
     ee_reg *mr;
{
  ee_reg *mrn;
 
  if (mr->Name.rn.UserName)
    {
      free (mr->Name.rn.UserName);
      mr->Name.rn.UserName = 0;
    }
  else
    {
      as_fatal ("unalloc_reg: ERROR had no name\n");
      return 0;
    }
 
  mrn = rp->alloc_head;

  while (mrn && ((unsigned) mr != (unsigned) mrn))
    mrn = mrn->NextInPool;

  if (mrn)
    {
      if (mr->PrevInPool)
	mr->PrevInPool->NextInPool = mr->NextInPool;
      else
	rp->alloc_head = mr->NextInPool;

      if (mr->NextInPool)
	mr->NextInPool->PrevInPool = mr->PrevInPool;
      else
	rp->alloc_tail = mr->PrevInPool;

      mr->NextInPool = rp->free_head;
      mr->PrevInPool = 0;
      mr->IsAllocd = 0;

      if (rp->free_head)
	rp->free_head->PrevInPool = mr;
      else
	rp->free_tail = mr;

      rp->free_head = mr;
      rp->nFree++;
      rp->nAlloc--;
    }
  else
    {
      as_fatal ("s_unalloc_reg: ERROR couldn't find register in pool\n");
      return 0;
    }

  return 1;
}


/* try to get register from free list of pool
   christen it with token tk */

void 
to_line_end ()
{
  char *s = input_line_pointer;

  while (*s && (*s != 0x0a))
    s++;

  input_line_pointer = s;
}

ee_reg*
alloc_reg (rp, tk)
     regPool *rp;
     char *tk;
{
  ee_reg	*mr = 0;

  if (!tk)
    as_fatal ("alloc_reg: no name set\n");

  if (!rp)
    as_fatal ("alloc_reg: ERROR null pointer\n");
  else
    {
      mr = rp->free_head;
      if (mr)
	{
	  rp->free_head = mr->NextInPool;
	  if (rp->free_head)
	    rp->free_head->PrevInPool = 0;
	  else
	    rp->free_tail = 0;

	  mr->NextInPool = rp->alloc_head;
	  if (rp->alloc_head)
	    rp->alloc_head->PrevInPool = mr;
	  else
	    rp->alloc_tail = mr;
	 
	  rp->alloc_head = mr;
	  mr->PrevInPool = 0;
	  mr->IsAllocd = 1;

	  if (mr->Name.rn.UserName)
	    as_fatal ("ERROR: alloc_reg already named '%s'\n", tk);

	  mr->Name.rn.UserName = tk;

	  rp->nFree--;
	  rp->nAlloc++;
	  if (rp->nAlloc>rp->MaxAlloc)
	    rp->MaxAlloc = rp->nAlloc;
	}
      else
 	{
	  as_fatal ("FAILED TO ALLOC REG '%s'\n", tk);
	  s_dump_pool(rp);
 	}
    }

  return mr;
}

char*
mygettoken (s, nstart, nend)
     char *s;
     char **nstart;
     char **nend;
{
  char *tk = 0;
  int tk_size = 0;

  *nstart = NULL;
  *nend = NULL;
 
  if (!s)
    return NULL;
 	
  if (*s == ',')	
    s++;	/* skip if start on, (which we should on all but first call) */

  while (*s && (*s==' ') && !(*s==0x0a))	
    s++;	/* cpp will have replaced tab with space chars.. */
 
  if (*s && (*s!=0x0a) && (*s!=',')) 		/* if not at comma */
    {
      *nstart = s;
      s++;
      while (*s && (*s!=',') && (*s!=' ') && (*s!=0x0a) ) 
	s++;	/* better strip tabs etc */
      *nend = s;
    }

  if (*nend && *nstart)
    {
      tk_size = ((int) *nend) - ((int) *nstart);
      if (tk_size > TK_MAX_SIZE)
	as_fatal ("token too big\n");
      else
	{
	  tk = (char *) malloc (tk_size+1);
	  if (!tk)
	    as_fatal ("failed to alloc token\n");
	  else
	    {
	      char *c = *nstart;
	      char *d = tk;

	      while ((int) c != (int) *nend)
		*d++ = *c++;
	      *d++ = 0;
	    }
	}
    }

  return tk;
}

static void
s_addpool (rp)
     regPool *rp;
{
  ee_reg *mr;
  char	*tk;
  char	*nstart;
  char	*nend = input_line_pointer;

  while ((tk = mygettoken(nend, &nstart, &nend)))
    {
      mr = ee_find_reg_struct (tk, MREG_ANY, 0);
      if (mr)
 	{
	  if (!s_add_to_pool (rp, mr))
	    {
	      as_fatal ("failed to add reg to pool\n");
	      return;
	    }
 	}
      else
	as_fatal ("s_addpool: failed\n");
    }
}

void 
s_freepool (rp)
     regPool *rp;
{
  ee_reg *mr;
  char	*tk;
  char	*nstart;
  char	*nend = input_line_pointer;

  while((tk = mygettoken (nend, &nstart, &nend)))
    {
      mr = ee_find_reg_struct (tk, MREG_ANY, 0);
      if (mr)
 	{
	  if (!s_unalloc_reg (rp, mr))
	    {
	      as_fatal ("failed to free reg to pool\n");
	      return;
	    }
 	}
      else
	as_fatal ("s_freepool: failed to find reg\n");

      if (tk)
	free (tk);
    }
}



void 
s_getreg (rp)
     regPool *rp;
{
  int regno;
  char	*tk;
  char	*nstart;
  char	*nend = input_line_pointer;

  while ((tk = mygettoken(nend, &nstart, &nend)))
    {
      regno = ee_find_reg (tk, MREG_ANY, 0);
      if (regno != -1)
 	{
	  as_fatal ("s_getreg: name '%s' already found\n", tk);
	  return;
 	}

      if (rp->ValidateName && !rp->ValidateName (tk))
 	{
	  as_fatal ("s_getreg: validatename failed for %s in rpool %s\n", tk, rp->name);
	  return;
 	}

      if (!alloc_reg (rp, tk))
 	{
	  as_fatal ("s_getreg: failed to alloc reg '%s'\n", tk);
	  return;
 	}
    }
} 




void 
s_haltifalloc (x)
     int x;
{
  ee_reg *mr;
  char	*tk;
  char	*nstart;
  char	*nend = input_line_pointer;

  tk = mygettoken (nend, &nstart, &nend);
  while (tk)
    {
      mr = ee_find_reg_struct (tk, MREG_ANY, 0);
      if (mr)
 	{
	  if (mr->IsAllocd)
	    as_fatal ("register IS already named+allocated '%s'\n", tk);
	  break;
 	}
      else
	as_fatal ("haltifalloc: name not known\n");

      tk = mygettoken (nend, &nstart, &nend);
    }

  to_line_end();
}


void 
s_setreg (rp)
     regPool *rp;
{
  char	*tk_reg;
  char	*tk_user;
  char	*nstart;
  char 	*nend;
  ee_reg *mr;

  tk_reg = mygettoken (input_line_pointer, &nstart, &nend);
  tk_user = mygettoken (nend, &nstart, &nend);
  if (!(tk_reg && tk_user))
    {
      as_fatal ("s_setreg: failed to tokenise\n");
      return;
    }

  mr = ee_find_reg_struct (tk_user, MREG_ANY, 0);
  if (mr)
    {
      as_fatal ("s_setreg: already used name '%s' '%s'\n", tk_reg, tk_user);
      return;
   }
  
  if (rp->ValidateName && !rp->ValidateName (tk_user))
    {
      as_fatal ("s_setreg: validatename failed for %s in rpool %s\n", tk_user, rp->name);
      return;
    }

  mr = ee_find_reg_struct (tk_reg, rp->regType, 0);
  if (!mr)
    {
      as_fatal ("s_setreg: failed to find name %s\n", tk_reg);
      return;
    }

  if (mr->IsPooled && !mr->IsAllocd)
    {
      as_fatal ("s_setreg: tried to set a pooled but non-allocd register '%s'\n", tk_reg);
      return;
    }

  if (mr->Name.rn.UserName)
    free (mr->Name.rn.UserName);

  mr->Name.rn.UserName = tk_user;
  if (tk_reg)
    free (tk_reg);

  to_line_end ();
}


/* gpr stuff */

void 
s_init_reg (x)
     int x;
{
  regPool *rp = rpTable[x];

  s_dispose_regpool (rp);
  s_addpool (rp);
  to_line_end ();
}

void 
s_list_reg (x)
     int x;
{
  regPool *rp = rpTable[x];

  s_dump_pool (rp);
  to_line_end ();
}

void 
s_add_reg (x)
     int x;
{
  regPool *rp = rpTable[x];

  s_addpool (rp);
  to_line_end ();
}

void 
s_free_reg (x)
     int x;
{
  regPool *rp = rpTable[x];

  s_freepool (rp);
  to_line_end();
}

void s_get_reg (x)
     int x;
{
  regPool *rp = rpTable[x];

  s_getreg (rp);
  to_line_end ();
}

void 
s_set_reg (x)
     int x;
{
  regPool *rp = rpTable[x];

  s_setreg (rp);
  to_line_end ();
}
