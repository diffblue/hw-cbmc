// The value of a net with two drivers, for all values of the drivers:
// wire and tri (Table 6-2), wand and triand (Table 6-3), wor and trior
// (Table 6-4), tri0 and tri1 (Tables 6-5 and 6-6).
module main;
  reg a, b;
  wire w;    assign w = a;  assign w = b;
  tri t;     assign t = a;  assign t = b;
  wand wa;   assign wa = a; assign wa = b;
  triand ta; assign ta = a; assign ta = b;
  wor wo;    assign wo = a; assign wo = b;
  trior to;  assign to = a; assign to = b;
  tri0 t0;   assign t0 = a; assign t0 = b;
  tri1 t1;   assign t1 = a; assign t1 = b;
  supply0 s0; assign s0 = a;
  supply1 s1; assign s1 = a;
  reg [3:0] values;
  integer i, j;
  initial begin
    values = 4'b01xz;
    for(i = 3; i >= 0; i = i - 1)
      for(j = 3; j >= 0; j = j - 1) begin
        a = values[i];
        b = values[j];
        #1 $display("%b %b: %b %b %b %b %b %b %b %b %b %b",
          a, b, w, t, wa, ta, wo, to, t0, t1, s0, s1);
      end
  end
endmodule
