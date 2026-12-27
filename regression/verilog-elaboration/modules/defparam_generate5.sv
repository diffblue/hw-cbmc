module sub;
  parameter P = 0;
  wire [7:0] value = P;
endmodule

module main;

  // A defparam at the module level that sets parameters of instances in
  // generate blocks (1800-2017 23.10.1).
  if(1) begin : block
    sub instance1();
  end

  for(genvar i = 0; i < 2; i++) begin : loop
    sub instance1();
  end

  defparam block.instance1.P = 9;
  defparam loop[1].instance1.P = 4;

  p0: assert final (block.instance1.value == 9);
  p1: assert final (loop[0].instance1.value == 0);
  p2: assert final (loop[1].instance1.value == 4);
  p3: assert final (block.instance1.value == 0);

endmodule
