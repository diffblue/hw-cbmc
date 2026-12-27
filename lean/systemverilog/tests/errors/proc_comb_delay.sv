// always_comb cannot contain timing controls (9.2.2.2.2)
module m(input logic b, output logic a);
  always_comb begin
    #1 a = b;
  end
endmodule
