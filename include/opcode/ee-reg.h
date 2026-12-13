/* ee-reg.h -- Register names for the EE and DVP assemblers.
   Copyright (C) 2000 Free Software Foundation, Inc.

This file is part of GAS, the GNU Assembler, and the GNU Binutils.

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

#ifndef EE_REG_H
#define EE_REG_H

/* Register classes.  These are bits, so that a lookup can accept
   several classes at once.  */
#define MREG_GPR	0x0001	/* General purpose registers.  */
#define MREG_COP0	0x0002	/* COP0 registers.  */
#define MREG_COP1	0x0008	/* FPU registers.  */
#define MREG_COP1C	0x0010	/* FPU control registers.  */
#define MREG_COP2	0x0020	/* VU0 floating point registers.  */
#define MREG_COP2C	0x0040	/* VU0 integer and control registers.  */
#define MREG_ANY	0xffff

/* The number of names a register can be looked up by.  */
#define EE_REG_NAMES	4

typedef struct ee_reg
{
  union
  {
    char *Names[EE_REG_NAMES];
    struct
    {
      /* The register's own name, e.g. "$4", "$f4" or "vf04".  */
      char *RegName;
      /* Alternative names, e.g. "a0" or "vf4".  */
      char *Alt0Name;
      char *Alt1Name;
      /* The name given to the register by .getreg or .setreg.  */
      char *UserName;
    } rn;
  } Name;

  /* Links in the free or allocated list of a register pool.  */
  struct ee_reg *PrevInPool;
  struct ee_reg *NextInPool;

  /* The register number.  */
  unsigned short RegNum;
  /* One of the MREG_* values.  */
  unsigned short RegType;

  /* Non-zero if the register is in a pool.  */
  char IsPooled;
  /* Non-zero if the register may be put in a pool.  */
  char IsPoolable;
  /* Non-zero if the register is allocated from its pool.  */
  char IsAllocd;

  /* Letters which may follow the name, e.g. "xyzw" for vf registers.  */
  char *Components;
} ee_reg;

extern ee_reg RegTable[];

/* Look up register NAME of one of the classes in TYPE.  If LEN is not
   NULL, store the length of the name in *LEN.  Return the register
   number, or -1 if NAME is not a register.  */
extern int ee_find_reg PARAMS ((char *, int, int *));

/* Likewise, but return the register's entry in RegTable, or NULL.  */
extern ee_reg *ee_find_reg_struct PARAMS ((char *, int, int *));

#endif /* EE_REG_H */
