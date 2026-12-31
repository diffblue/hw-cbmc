// Virtual interfaces refer to interface instances (1800-2017 25.9)
interface bus #(parameter W = 8) (input logic clk);
  logic [W-1:0] data = 0;
  logic valid = 0;
  int count = 0;
  struct packed { logic [3:0] hi, lo; } st;
  logic [7:0] mem [0:3];
  function int twice(int x); return 2 * x + count; endfunction
  task send(input logic [W-1:0] v);
    @(posedge clk) data = v;
    count++;
  endtask
  modport src(output data, output valid, import send);
  modport dst(input data, input valid);
endinterface

package pkg;
  // a class that does not know the instance
  class Driver;
    virtual bus vif;
    virtual bus.dst mon;
    function new(virtual bus v); vif = v; mon = v; endfunction
    task run(int n);
      for(int i = 1; i <= n; i++) begin
        @(posedge vif.clk);
        vif.data <= 10 * i;
        vif.valid <= ~vif.valid;
      end
    endtask
    function virtual bus get(); return vif; endfunction
  endclass

  class Config #(type T = int);
    static T values [string];
    static function void set(string n, T v); values[n] = v; endfunction
    static function T get(string n); return values[n]; endfunction
  endclass
endpackage

module child(bus.dst p);
  // an interface port as the value of a virtual interface
  virtual bus v;
  initial begin v = p; #1 $display("port %s", v == main.b0 ? "b0" : "other"); end
endmodule

module main;
  import pkg::*;
  logic clk = 0;
  bus b0(clk), b1(clk);
  bus #(16) wide(clk);
  child c(b0);
  virtual bus v, w = b1, arr [2];
  virtual bus #(16) vw;
  Driver d0, d1;

  always #5 clk = ~clk;

  task automatic poke(virtual bus x, logic [7:0] value);
    x.data = value;
  endtask

  initial begin
    $display("null %0d %0d", v == null, w == null);
    // reads and writes through the virtual interface are those of the instance
    v = b0;
    v.data = 8'h12;
    v.st.hi = 4'ha; v.st.lo = 4'h5;
    v.mem[2] = 8'h77;
    v.data[7:4] = 4'h9;
    $display("%h %h %h %0d", b0.data, b0.st, b0.mem[2], v == b0);
    b0.data = 8'h34;
    $display("%h %h", v.data, v.data[3:0]);
    // another instance
    v = w;
    v.data = 8'h56;
    $display("%h %h %0d %0d", b0.data, b1.data, v == b1, v != b0);
    // parameters, functions and tasks
    vw = wide;
    vw.data = 16'habcd;
    $display("%h %0d %0d", wide.data, vw.W, w.W);
    w.count = 5;
    $display("%0d", w.twice(4));
    #1 w.send(8'h99);
    $display("%0t %h %0d", $time, b1.data, b1.count);
    // arrays, arguments, and modports
    arr = '{b0, b1};
    foreach(arr[i]) arr[i].data = 8'(i + 1);
    poke(b0, arr[0].data + 8'd40);
    $display("%0d %0d", b0.data, b1.data);
    v = arr[0];
    $display("%0d", v.dst.data);
    // class properties
    d0 = new(b0); d1 = new(b1);
    fork d0.run(3); d1.run(2); join
    #1 $display("%0t %0d %0d %0d", $time, b0.data, b1.data, d0.mon.data);
    $display("%0d %0d %0d", b0.valid, d1.get().valid, d1.vif == w);
    // a class that is parameterized with a virtual interface type
    Config#(virtual bus)::set("x", b1);
    d0.vif = Config#(virtual bus)::get("x");
    d0.vif.data = 77;
    $display("%0d %0d %p", b1.data, Config#(virtual bus)::get("y") == null, d0.vif);
    $finish(0);
  end
endmodule
