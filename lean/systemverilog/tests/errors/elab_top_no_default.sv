// a module that is not instantiated, with a parameter without a default,
// is not implicitly instantiated (6.20.2, 23.3.1): the design has no
// top-level module
module top #(parameter int N) ();
  logic [N-1:0] x;
endmodule
