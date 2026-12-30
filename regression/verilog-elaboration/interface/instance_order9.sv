// The replication count of an assignment pattern, which is connected to
// a port that is not an interface port, refers to cfg, which is declared
// later.
interface cfg_if; localparam N = 2; endinterface
interface J(input logic x[0:1]); endinterface
module leaf(J s); p0: assert final (s.x[1]); p1: assert final (!s.x[1]); endmodule
module main;
  leaf l(.s(j));
  cfg_if cfg();
  J j(.x('{cfg.N{1'b1}}));
endmodule
