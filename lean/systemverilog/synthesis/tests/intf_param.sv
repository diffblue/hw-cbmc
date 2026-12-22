// Parameterized interfaces (25.3, 23.10): specializations with their own
// widths, an always procedure and a generate loop inside the interface,
// nested interface instances, a task imported through a modport (25.7),
// modport selection at the instance, and a generic interface port that
// takes the parameters of the connected instance.
interface cnt_if #(parameter int W = 3) (input logic clk, input logic rst);
  logic [W-1:0] n;
  logic en;
  always_ff @(posedge clk or posedge rst)
    if (rst) n <= '0;
    else if (en) n <= n + 1'b1;
  logic [W-1:0] g;
  for (genvar i = 0; i < W; i++) begin : gb
    assign g[i] = n[W-1-i];
  end
  task automatic set_en(input logic v);
    en = v;
  endtask
  modport ctl (output en, input n, g, import set_en);
endinterface

interface pair_if (input logic clk, input logic rst);
  cnt_if #(.W(2)) a(.clk(clk), .rst(rst));
  cnt_if #(.W(5)) b(.clk(clk), .rst(rst));
endinterface

module user (interface c, input logic e, output logic [4:0] o);
  always_comb begin
    c.set_en(e);
    o = 5'(c.g);
  end
endmodule

module top (input logic clk, rst, e1, e2, output logic [4:0] o1, o2, output logic [1:0] an);
  pair_if p(.clk(clk), .rst(rst));
  user u1(.c(p.a.ctl), .e(e1), .o(o1));
  user u2(.c(p.b), .e(e2), .o(o2));
  assign an = p.a.n;
endmodule
