// The result variable of a static function keeps its value between calls
// (13.4.1, 13.4.2): cnt returns 1, 2, 3, ... across calls and clock cycles,
// so x exceeds 2 (x is 2 after the first edge, 4 after the second).
module main(input clk);
  function int cnt(); cnt++; endfunction
  int x = 0;
  always @(posedge clk) begin void'(cnt()); x <= cnt(); end
  assert property (@(posedge clk) x <= 2);
endmodule
