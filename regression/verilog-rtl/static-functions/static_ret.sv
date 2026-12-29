// The result variable of a static function (13.4.1, 13.4.2) is a static
// variable: it keeps its value between calls, also across clock cycles,
// and is shared by all calls (two per cycle here).  A call in an initial
// procedure is executed once at time 0: the initial value of the
// register of 'cnt2.cnt2'.
module static_ret(input logic clk, output bit [3:0] x, z);
  function bit [3:0] cnt(); cnt++; endfunction
  function bit [3:0] cnt2(); cnt2 = cnt2 + 4'd1; endfunction
  initial void'(cnt2());
  always @(posedge clk) begin
    void'(cnt());
    x <= cnt();
    z <= cnt2();
  end
endmodule
