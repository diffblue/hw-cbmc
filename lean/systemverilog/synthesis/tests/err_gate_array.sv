// Arrays of gate instances (28.3.5) and the tri-state gates notif0 and
// bufif0 (28.5) are reported; their outputs are undriven.  The scalar
// gate is synthesized.
module err_gate_array(input logic [1:0] a, b, input logic en,
                      output wire [1:0] y, output wire z, t, s);
  and g[1:0] (y, a, b);
  notif0 (z, a[0], en);
  bufif0 (t, a[1], en);
  nor (s, a[0], b[0]);
endmodule
