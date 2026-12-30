// Two instances in one instantiation are parameterized separately: v
// does not wait for i, but u does, and i refers to v.
interface I #(parameter W=8)(); logic [W-1:0] d; endinterface
module use_i(I p); wire [7:0] q = 5; endmodule
module main(input x);
  I j();
  use_i v(.p(j)), u(.p(i));
  I #(.W($bits(v.q))) i();
  p0: assert final ($bits(i.d) == 8);
  p1: assert final ($bits(i.d) == 9);
endmodule
