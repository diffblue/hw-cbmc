// A.5.4: every terminal of a UDP instance is an expression; none is empty
// (here of a UDP declared after the module, 29.3).
module m(input wire a, output wire y);
  inv u (y, );
endmodule
primitive inv (output y, input a);
  table
    0 : 1;
    1 : 0;
  endtable
endprimitive
