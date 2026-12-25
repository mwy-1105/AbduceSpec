/*@
    requires n >= 0;
    ensures \result >= 0;
    ensures \result == (int)((n+1)*(n)/2);
    assigns \nothing;
*/
int sum(int n) {
    int s = 0;
    int k = 0;
    /*@
        loop invariant 0 <= k <= n+1;
        loop invariant s == (k-1)*(k)/2;
        loop assigns k, s;
        loop variant n - k;
    */
    while(k <= n) {    
        s = s + k;
        k = k + 1;
    }
    return s;
}