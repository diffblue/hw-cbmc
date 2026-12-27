class C;
  rand int x, y, z;
  constraint c { solve x before y; solve y before z; }
  constraint d { solve z before x; }
endclass
