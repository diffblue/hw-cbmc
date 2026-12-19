module m(input logic [1:0] s, output logic y);
  always_comb
    case (s)
      default: y = 0;
      2'd1: y = 1;
      default: y = 1;
    endcase
endmodule
