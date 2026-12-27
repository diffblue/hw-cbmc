class C;
  rand bit [3:0] x;
  rand int y[2];
  constraint c { unique {x, y}; }
endclass
