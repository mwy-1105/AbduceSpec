/*@
requires n >= 0;
requires \valid(sum);
requires \valid(a + (0..n-1));
ensures \result >= 0;
ensures *sum == \result * x;
assigns *sum;
*/
int func(int *a, int n, int x, int *sum) {
    int p = 0;
    int count = 0;
    *sum = 0;

    /*@
    loop invariant 0 <= p;
    loop invariant 0 <= count;
    loop invariant *sum == count*x;
    loop invariant *sum == count * x;
    loop invariant *sum == (count * x);
    loop assigns p;
    loop assigns count;
    loop assigns *sum;
    loop variant n-p;
    */
    while (p < n) {
        if (a[p] == x) {
            count = count + 1;
            *sum = *sum + x;
        }
        p = p + 1;
    }
    Label_a:
    *sum += 0;
    //@ assert \at(*sum, Label_a) == count*x;
    return count;
}