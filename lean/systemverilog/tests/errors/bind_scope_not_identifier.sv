// with a list of target instances, the target scope is a module or
// interface identifier (A.1.4)
module chk; endmodule
module leaf; endmodule
module top;
  leaf u();
endmodule

bind top.u : top.u chk c();
