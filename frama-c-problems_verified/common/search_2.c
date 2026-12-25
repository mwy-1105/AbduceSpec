
int arraySearch(int *a, int x, int n) {
    int p = 0;

    
    while (p < n) {
        if (a[p] == x) {
            return 1;
        }
        p++;
    }
    return 0;
}