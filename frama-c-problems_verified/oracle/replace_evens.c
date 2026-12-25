/*@
    requires \valid(a+(0..n-1));
    requires n > 0;
    ensures \forall integer i; 0 <= i < n && i%2==0 ==> a[i] == 0;
*/
void func(int *a, int n) {
    /*@
        loop invariant \forall integer j; 0 <= j < i && j%2==0 ==> a[j] == 0;
        loop invariant 0 <= i;
        loop assigns i;
        loop assigns a[0..n-1];
        loop variant n-i;
    */
    for (int i = 0; i < n; i++) {
        if (i%2==0) 
            a[i] = 0;
    }
}