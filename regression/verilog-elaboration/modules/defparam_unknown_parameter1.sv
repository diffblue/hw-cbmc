module sub;
  parameter P = 0;
  wire [7:0] value = P;
endmodule

module main;

  // There is no parameter Q (1800-2017 23.10.1).
  if(1) begin : block
    sub instance1();
    defparam instance1.Q = 9;
  end

endmodule
