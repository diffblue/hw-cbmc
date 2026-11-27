// The parameter values of a and b refer to each other's members.
module foo #(parameter P = 1); wire [P-1:0] x; endmodule
module main;
  foo #($bits(b.x)) a();
  foo #($bits(a.x)) b();
endmodule
