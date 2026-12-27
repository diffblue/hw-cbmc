module sub(output [7:0] value);
  parameter P = 0;
  assign value = P;
endmodule

module main;

  // defparam for the elements of instance arrays (1800-2017 23.3.2, 23.10.1)
  wire [7:0] a_value[1:0];
  sub a[1:0](a_value);
  defparam a[1].P = 9;

  if(1) begin : block
    wire [7:0] value[1:0][0:2];
    sub b[1:0][3](value);
    defparam b[1][2].P = 5;
  end

  p0: assert final (a_value[1] == 9);
  p1: assert final (a_value[0] == 0);
  p2: assert final (block.value[1][2] == 5);
  p3: assert final (block.value[0][2] == 0);
  p4: assert final (block.value[1][2] == 0);

endmodule
