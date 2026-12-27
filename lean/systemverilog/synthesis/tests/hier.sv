// Instances are flattened with hierarchical names; generate loops and
// parameter overrides are elaborated by the front end.
module add #(parameter W = 4) (input logic [W-1:0] x, y, output logic [W-1:0] s);
  assign s = x + y;
endmodule
module hier(input logic [7:0] a, b, output logic [7:0] s, output logic [3:0] t);
  add #(.W(8)) u0(.x(a), .y(b), .s(s));
  for (genvar i = 0; i < 2; i++) begin : g
    add #(.W(2)) u(.x(a[2*i +: 2]), .y(b[2*i +: 2]), .s(t[2*i +: 2]));
  end
endmodule
