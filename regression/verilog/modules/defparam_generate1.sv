module sub;
  parameter P = 0;
  wire [7:0] value = P;
endmodule

module main;

  // A defparam in a generate block that overrides a parameter of an instance
  // in the same block (1800-2017 23.10.1).
  if(1) begin : block
    sub instance1();
    defparam instance1.P = 9;
  end

  for(genvar i = 0; i < 2; i++) begin : loop
    sub instance1();
    defparam instance1.P = i + 5;
  end

  p0: assert final (block.instance1.value == 9);
  p1: assert final (loop[0].instance1.value == 5);
  p2: assert final (loop[1].instance1.value == 6);

  // the defparam is not ignored
  p3: assert final (block.instance1.value == 0);

endmodule
