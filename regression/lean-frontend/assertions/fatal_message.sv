module main(input clk);
  reg [3:0] q = 0;

  always @(posedge clk) begin
    q <= q == 5 ? 0 : q + 1;
    if(q > 5)
      $fatal($sformatf("q is %0d", q));
  end

  a: assert property (@(posedge clk) q <= 5);
endmodule
