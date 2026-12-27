module m(input logic [1:0] s, output logic y);
  always_comb
    casez (s) inside
      2'b1?: y = 1;
      default: y = 0;
    endcase
endmodule
