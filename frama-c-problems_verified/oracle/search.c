/*@ 
requires n > 0;
requires \valid_read(a + (0..n-1));
assigns \nothing;
ensures (\exists integer k; 0 <= k < n && x == a[k]) ==> (\result == 1);
ensures (\forall integer k; 0 <= k < n ==> x != a[k]) ==> (\result == 0);
*/
int arraysearch(int* a, int x, int n) { 
  /*@ 
     loop invariant 0 <= p <= n;
     loop invariant \forall integer k;  0 <= k < p ==> x != a[k];
     loop assigns p;
     loop variant n-p;
 */
  for (int p = 0; p < n; p++) {
    // STart
    if (x == a[p]) 
       return 1;
    // End
  }
  return 0;
} 