module main;

  logic [3:0] a;
  localparam P = $onehot(4'b1x00), Q = $onehot0(4'bzzzz);

  initial begin
    a = 4'b1x0z;
    $display("a %b %b", $onehot(a), $onehot0(a));
    a = 4'bxxzz;
    $display("b %b %b", $onehot(a), $onehot0(a));
    a = 4'b11x0;
    $display("c %b %b", $onehot(a), $onehot0(a));
    $display("const %b %b", P, Q);
  end

endmodule
