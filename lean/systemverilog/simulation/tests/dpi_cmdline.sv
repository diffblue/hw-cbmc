// built-in DPI imports of the UVM library (35.5): command line and tool
module top;
  import "DPI-C" function string uvm_dpi_get_next_arg_c(int init);
  import "DPI-C" function string uvm_dpi_get_tool_name_c();
  import "DPI-C" function string uvm_dpi_get_tool_version_c();
  initial begin
    string a = uvm_dpi_get_next_arg_c(1);
    $display("arg=[%s]", a);
    a = uvm_dpi_get_next_arg_c(0);
    $display("arg=[%s]", a);
    $display("tool=%s", uvm_dpi_get_tool_name_c());
    $display("version nonempty=%0d", uvm_dpi_get_tool_version_c() != "");
  end
endmodule
