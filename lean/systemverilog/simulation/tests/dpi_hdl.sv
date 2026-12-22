// built-in DPI imports of the UVM library (35.5): hierarchical access
module sub;
  logic [7:0] r = 8'h5a;
  wire [3:0] w = 4'hc;
endmodule
module top;
  typedef logic [1023:0] uvm_hdl_data_t;
  import "DPI-C" context function int uvm_hdl_check_path(string path);
  import "DPI-C" context function int uvm_hdl_deposit(string path, uvm_hdl_data_t value);
  import "DPI-C" context function int uvm_hdl_force(string path, uvm_hdl_data_t value);
  import "DPI-C" context function int uvm_hdl_release_and_read(string path, inout uvm_hdl_data_t value);
  import "DPI-C" context function int uvm_hdl_release(string path);
  import "DPI-C" context function int uvm_hdl_read(string path, output uvm_hdl_data_t value);
  sub u();
  logic [15:0] v = 16'h1234;
  uvm_hdl_data_t d;
  initial begin
    $display("check %0d %0d %0d %0d", uvm_hdl_check_path("top.v"), uvm_hdl_check_path("top.u.r"),
             uvm_hdl_check_path("top.u"), uvm_hdl_check_path("top.nope"));
    $display("read %0d %h", uvm_hdl_read("top.v", d), d[15:0]);
    $display("upper bits %0d", d[1023:16] == 0);
    $display("read u.r %0d %h", uvm_hdl_read("top.u.r", d), d[7:0]);
    $display("read net %0d %h", uvm_hdl_read("top.u.w", d), d[3:0]);
    $display("read missing %0d", uvm_hdl_read("top.zz", d));
    $display("deposit %0d", uvm_hdl_deposit("top.u.r", 1024'hff));
    $display("u.r=%h", u.r);
    $display("deposit wide %0d", uvm_hdl_deposit("top.v", 1024'h123456));
    $display("v=%h", v);
    $display("deposit net %0d", uvm_hdl_deposit("top.u.w", 1024'h1));
    $display("deposit missing %0d", uvm_hdl_deposit("top.q", 1024'h1));
    $display("force %0d release %0d rar %0d", uvm_hdl_force("top.v", 1024'h1), uvm_hdl_release("top.v"),
             uvm_hdl_release_and_read("top.v", d));
  end
endmodule
