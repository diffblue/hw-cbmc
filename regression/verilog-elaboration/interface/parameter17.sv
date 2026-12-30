// An array of interface ports is bound to a replication in an assignment
// pattern (1800-2017 10.9.1); each element of the array takes the
// parameters of the instance it is bound to.
interface I #(parameter W = 8)();
  logic [W-1:0] d;
endinterface

module pu(I t[0:3]);
  p0: assert final ($bits(t[0].d) == 4 && $bits(t[1].d) == 6 &&
                    $bits(t[2].d) == 4 && $bits(t[3].d) == 6);
  p1: assert final ($bits(t[1].d) == 4);
endmodule

module main;
  pu u(.t('{2{i, j}}));
  I #(4) i();
  I #(6) j();
endmodule
