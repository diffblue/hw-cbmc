// A.5.4: the terminals of a UDP instance are connected by position (here
// to a UDP declared after the module, 29.3).
module m(input wire a, output wire y);
  inv u (.y(y), .a(a));
endmodule
primitive inv (output y, input a);
  table
    0 : 1;
    1 : 0;
  endtable
endprimitive
