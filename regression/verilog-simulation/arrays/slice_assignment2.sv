// Slices of unpacked arrays as targets of continuous assignments, output
// ports and always_comb (IEEE 1800-2017 7.4.5, 9.2.2.2.1, 10.3, 23.3.3).

module sub(output logic [3:0] x[0:1]);
  assign x = '{4'd5, 4'd6};
endmodule

module top;
  logic [3:0] a[7:0], src[2:0];
  wire [3:0] w[3:0];
  int m[0:1][3:0];
  int i;

  assign a[2:0] = src;
  sub u1(a[7:6]);
  sub u2(w[2:1]);

  // sensitive to the index of the row
  always_comb m[i][2:1] = '{1, 2};

  initial begin
    src = '{4'd1, 4'd2, 4'd3};
    #1 $display("%p", a);
    $display("%p", w);
    $display("%p", m);
    src[1] = 9; i = 1;
    #1 $display("%p", a);
    $display("%p", m);
  end
endmodule
