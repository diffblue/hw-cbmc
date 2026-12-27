// Precedence: ! binds tighter than &&, && tighter than ||, and
// || tighter than -> and <->.
`define A

module main;

`ifdef (!B && A || B)
  initial $display("p0: ifdef");
`else
  initial $display("p0: else");
`endif

`ifdef (B && B || A)
  initial $display("p1: ifdef");
`else
  initial $display("p1: else");
`endif

`ifdef (B -> B || A)
  initial $display("p2: ifdef");
`else
  initial $display("p2: else");
`endif

`ifdef (A -> B -> A)
  initial $display("p3: ifdef");
`else
  initial $display("p3: else");
`endif

endmodule
