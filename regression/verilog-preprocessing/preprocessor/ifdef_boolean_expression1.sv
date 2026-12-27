// Boolean expressions in `ifdef (IEEE 1800-2023 22.6)
`define A
`define B

module main;

`ifdef (A && B)
  initial $display("p0: ifdef");
`else
  initial $display("p0: else");
`endif

`ifdef (A && !C)
  initial $display("p1: ifdef");
`else
  initial $display("p1: else");
`endif

`ifdef (C || (A && B))
  initial $display("p2: ifdef");
`else
  initial $display("p2: else");
`endif

`ifdef (C -> A)
  initial $display("p3: ifdef");
`else
  initial $display("p3: else");
`endif

`ifdef (A <-> C)
  initial $display("p4: ifdef");
`else
  initial $display("p4: else");
`endif

`ifndef (A && C)
  initial $display("p5: ifndef");
`else
  initial $display("p5: else");
`endif

`ifdef (C)
  initial $display("p6: ifdef");
`elsif (A && B)
  initial $display("p6: elsif");
`else
  initial $display("p6: else");
`endif

endmodule
