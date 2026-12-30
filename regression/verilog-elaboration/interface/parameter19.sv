// The parameter value of i refers to a member of f through a function.
interface I #(parameter W = 8)(); logic [W-1:0] d; endinterface
module use_i(I p); endmodule
module foo(input x); wire [7:0] q = 5; endmodule
module main(input x);
  function [7:0] width; input z; width = $bits(f.q); endfunction
  use_i u(.p(i));
  foo f(x);
  I #(width(0)) i();
  p0: assert final ($bits(i.d) == 8);
  p1: assert final ($bits(i.d) == 9);
endmodule
