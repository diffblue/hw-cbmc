class C;
  rand int x;
  int y;
  constraint c { solve x before y; }
endclass
