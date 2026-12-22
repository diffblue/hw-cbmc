// Latches: always_latch, and a latch inferred for a combinational
// procedure that does not assign on all paths (warning).
module latch(input logic g, input logic [1:0] sel, input logic [3:0] d,
             output logic [3:0] q, output logic [3:0] y, output logic [3:0] z);
  always_latch
    if (g) q <= d;
  always @* begin
    if (sel == 2'd1) y = d;
  end
  // all values of sel are covered: no latch
  always_comb
    case (sel)
      2'd0: z = 4'd0;
      2'd1: z = d;
      2'd2: z = ~d;
      2'd3: z = 4'hf;
    endcase
endmodule
