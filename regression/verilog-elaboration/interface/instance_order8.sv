// As instance_order7, for a port of l that is connected directly to the
// array element.
interface cfg_if; localparam SEL = 1; endinterface
interface I; logic a; endinterface
module leaf(I s); p0: assert final (s.a); p1: assert final (!s.a); endmodule
module main;
  I arr[0:1]();
  assign arr[0].a = 0, arr[1].a = 1;
  leaf l(.s(arr[cfg.SEL]));
  cfg_if cfg();
endmodule
