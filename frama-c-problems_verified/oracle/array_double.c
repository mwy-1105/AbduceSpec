/*@
ensures \forall integer i; 0 <= i < n ==> a[i] == \old(a[i]) * 2;
*/
void arrayDouble(int *a, unsigned int n) {
    int p = 0;

    /*@
    loop invariant \forall integer k; p <= k < n ==> a[k] == \at(a[k], Pre);
    loop invariant \forall integer k; 0 <= k < p ==> a[k] == 2 * \at(a[k], Pre);
    loop invariant 0 <= p;
    loop assigns p;
    loop assigns a[0..n-1];
    loop variant n - p;
    */
    while (p < n) {
        a[p] = a[p] * 2;
        p = p + 1;
    } 
}