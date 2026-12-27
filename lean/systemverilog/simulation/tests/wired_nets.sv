// Net types and the resolution of several drivers (6.6, 28.12.4, 28.15):
// the truth tables of wire/tri (Table 6-2), wand/triand (Table 6-3),
// wor/trior (Table 6-4) and tri0/tri1 (Tables 6-5, 6-6); supply nets;
// drivers of different bits; drivers with strengths on wired nets.
module top;
  logic a, b;
  logic [3:0] vals;
  wire w; tri t; wand wa; triand ta; wor wo; trior to; tri0 t0; tri1 t1;
  supply0 s0; supply1 s1;
  wor [7:0] bus;
  wand ws;
  assign w = a;  assign w = b;
  assign t = a;  assign t = b;
  assign wa = a; assign wa = b;
  assign ta = a; assign ta = b;
  assign wo = a; assign wo = b;
  assign to = a; assign to = b;
  assign t0 = a; assign t0 = b;
  assign t1 = a; assign t1 = b;
  assign s0 = a;
  assign s1 = b;
  assign bus[3:0] = {a, b, a, b};
  assign bus[7:2] = {6{a}};
  // 28.12.4: wired logic resolves drivers of the same strength only
  assign (weak1, weak0) ws = a;
  assign (pull1, pull0) ws = b;
  initial begin
    vals = 4'b01xz;
    $display("a b : wire tri wand triand wor trior tri0 tri1 supply0 supply1 bus ws");
    for (int i = 3; i >= 0; i--)
      for (int j = 3; j >= 0; j--) begin
        a = vals[i]; b = vals[j];
        #1 $display("%b %b : %b %b %b %b %b %b %v %v %v %v %b %v", a, b, w, t, wa, ta, wo, to, t0, t1, s0, s1, bus, ws);
      end
  end
endmodule
