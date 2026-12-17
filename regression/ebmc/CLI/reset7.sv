module main(input clk, input rst_n);

  reg seen = 0;
  reg [3:0] c;

  always @(posedge clk) begin
    seen <= 1;
    if (!rst_n) c <= 0; else c <= c + 1;
  end

  p_once: assert property (@(posedge clk) seen -> rst_n);

  p_count: assert property (@(posedge clk) seen -> c != 3);

endmodule
