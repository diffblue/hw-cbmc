class C;
  randc bit [3:0] x;
  rand bit [3:0] y;
  constraint c { unique {x, y}; }
endclass
