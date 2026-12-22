// A.5.4: an instance of a UDP takes delays (delay2), not parameter
// assignments (here of a UDP declared after the module, 29.3).
module m(input wire a, output wire y);
  inv #(.d(1)) u (y, a);
endmodule
primitive inv (output y, input a);
  table
    0 : 1;
    1 : 0;
  endtable
endprimitive
