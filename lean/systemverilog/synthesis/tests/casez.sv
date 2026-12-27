// casez and casex: z, ? (and x for casex) in the labels are wildcards
// (12.5.1); x and z bits of constants elsewhere are don't-care values
// (synthesized as 0, with a warning).
module prio(input logic [3:0] req, output logic [1:0] grant, output logic [1:0] g2,
             output logic [3:0] k);
  always_comb begin
    casez (req)
      4'b???1: grant = 2'd0;
      4'b??10: grant = 2'd1;
      4'b?100: grant = 2'd2;
      default: grant = 2'd3;
    endcase
    casex (req)
      4'b1xxx: g2 = 2'd3;
      4'b01xx: g2 = 2'd2;
      default: g2 = 2'd0;
    endcase
  end
  assign k = 4'b10x1;
endmodule
