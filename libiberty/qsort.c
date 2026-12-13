/* qsort as the GNU C library sorts.
   This file is in the public domain.  */

/* The GNU C library sorts with a merge sort, which keeps elements that
   compare equal in the order it found them; msvcrt's qsort does not.
   nm, objdump, ld and bfd sort symbols, sections and tables with qsort,
   and built for Windows they would list the elements that compare
   equal in another order than on GNU/Linux.  configure builds this file
   for MinGW hosts.  */

#include "ansidecl.h"
#include "libiberty.h"

#include <stddef.h>
#include <stdlib.h>
#include <string.h>

typedef int (*qsort_cmp) PARAMS ((const PTR, const PTR));

static void msort_with_tmp PARAMS ((char *, size_t, size_t, qsort_cmp,
				    char *));

/* Sort the N elements of S bytes at B, merging through T, which has
   room for N of them: the two halves first, then their merge, which
   takes the element of the first half while it does not compare
   greater.  */

static void
msort_with_tmp (b, n, s, cmp, t)
     char *b;
     size_t n;
     size_t s;
     qsort_cmp cmp;
     char *t;
{
  char *tmp;
  char *b1, *b2;
  size_t n1, n2;

  if (n <= 1)
    return;

  n1 = n / 2;
  n2 = n - n1;
  b1 = b;
  b2 = b + n1 * s;

  msort_with_tmp (b1, n1, s, cmp, t);
  msort_with_tmp (b2, n2, s, cmp, t);

  tmp = t;
  while (n1 > 0 && n2 > 0)
    {
      if ((*cmp) (b1, b2) <= 0)
	{
	  memcpy (tmp, b1, s);
	  tmp += s;
	  b1 += s;
	  --n1;
	}
      else
	{
	  memcpy (tmp, b2, s);
	  tmp += s;
	  b2 += s;
	  --n2;
	}
    }
  if (n1 > 0)
    memcpy (tmp, b1, n1 * s);
  memcpy (b, t, (n - n2) * s);
}

void
qsort (b, n, s, cmp)
     PTR b;
     size_t n;
     size_t s;
     qsort_cmp cmp;
{
  char *t;

  if (n <= 1 || s == 0)
    return;
  t = (char *) xmalloc (n * s);
  msort_with_tmp ((char *) b, n, s, cmp, t);
  free (t);
}
