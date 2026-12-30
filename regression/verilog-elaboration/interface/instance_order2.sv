// The parameter value of the interface instance i refers to the instance f,
// which is hence parameterized before i, and u after i.
interface I #(parameter W = 8)();
  logic [W-1:0] d;
endinterface

module use_i(I p);
endmodule

module foo(input x);
  wire [7:0] q = 5;
endmodule

module main(input x);
  use_i u(.p(i));
  foo f(x);
  I #($bits(f.q)) i();

  p0: assert final ($bits(i.d) == 8);
  p1: assert final ($bits(i.d) == 9);
endmodule
