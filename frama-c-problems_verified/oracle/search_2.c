/*@
ensures \result == 1 <==> (\exists integer i; 0 <= i < n && a[i] == x);
assigns \nothing;
*/
int arraySearch(int *a, int x, int n) {
    int p = 0;

    /*@
    loop invariant 0 <= p;
    loop invariant (\forall integer k; 0 <= k < p ==> a[k] != x);
    loop assigns p;
    loop variant n-p;
    */
    while (p < n) {
        if (a[p] == x) {
            return 1;
        }
        p++;
    }
    return 0;
}