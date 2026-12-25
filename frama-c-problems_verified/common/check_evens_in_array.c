int areElementsEven(int *a, int n) {
    int p = 0;

    while (p < n) {
        if (a[p] % 2 != 0) {
            return 0;
        }
        p = p + 1;
    }
    return 1;
}