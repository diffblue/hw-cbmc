module main(input clk, input i);
  reg r = 0, s = 0;

  always @(posedge clk) begin
    r <= i;
    s <= r;
  end

  p1: assert property (@(posedge clk) r == $past(i));
  p2: assert property (@(posedge clk) s == $past(r));
  // false: s is the input delayed by two cycles
  p3: assert property (@(posedge clk) s == $past(i));
endmodule
