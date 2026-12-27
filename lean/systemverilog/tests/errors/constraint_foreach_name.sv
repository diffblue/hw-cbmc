class C;
  rand int a[4];
  constraint c { foreach (a[a]) a[a] > 0; }
endclass
