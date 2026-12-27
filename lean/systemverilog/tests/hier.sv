// Hierarchical references (23.6) and generate block names (27.6)
module leaf #(parameter W = 4) (input logic [W-1:0] d);
  logic [W-1:0] r;
  function automatic logic [W-1:0] inv(logic [W-1:0] x); return ~x; endfunction
endmodule

module mid;
  logic [7:0] d8;
  leaf #(8) u (.d(d8));
  for (genvar i = 0; i < 2; i++) begin : g
    logic [3:0] v;
    leaf l (.d(v));
  end
  if (1) begin
    logic flag;
  end
endmodule

module root;
  mid m ();
  logic [7:0] x;
  logic [3:0] y;
  logic f;
  initial begin
    x = m.u.r;
    y = m.g[1].l.r;
    f = m.genblk2.flag;
    x = $root.root.m.u.inv(x);
    y = m.g[0].v;
  end
endmodule
