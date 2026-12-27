module sub;
  parameter P = 0;
  wire [7:0] value = P;
endmodule

module main;
  sub instance1();

  if(1) begin : block
    sub instance2();
    defparam main.block.instance2.P = 2;
  end

  // A hierarchical name that starts with the name of the top-level
  // module (1800-2017 23.8, 23.10.1).
  defparam main.instance1.P = 1;

  p0: assert final (instance1.value == 1);
  p1: assert final (block.instance2.value == 2);
endmodule
