// a bind directive instantiates a module, an interface or a program, not
// a user-defined primitive (23.11, A.1.4)
primitive inv (output o, input i);
  table
    0 : 1;
    1 : 0;
  endtable
endprimitive
module leaf; wire a, b; endmodule
module top;
  leaf u();
endmodule

bind leaf inv g(b, a);
