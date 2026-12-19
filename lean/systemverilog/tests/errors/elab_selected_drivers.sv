// both generate blocks are selected: 'v' has a procedural and a
// continuous assignment (6.5, 27.5)
module top #(parameter bit A = 1, parameter bit B = 1) (input logic d, output logic q);
  logic v;
  if (A) begin : g_a
    always_comb v = 1'b0;
  end
  if (B) begin : g_b
    assign v = d;
  end
  assign q = v;
endmodule
