// the restrictions of always_comb apply to always_latch (9.2.2.3)
module m(input logic en, d, output logic q);
  always_latch begin
    wait (en) q = d;
  end
endmodule
