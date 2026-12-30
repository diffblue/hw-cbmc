// uvm_dpi_get_next_arg_c (uvm_svcmd_dpi.c) with arguments; the arguments are in dpi_args.desc
module top;
  import "DPI-C" function string uvm_dpi_get_next_arg_c(int init);
  initial begin
    string a;
    repeat (2) begin
      a = uvm_dpi_get_next_arg_c(1);
      while (a != "") begin
        $display("arg=[%s]", a);
        a = uvm_dpi_get_next_arg_c(0);
      end
      // past the end
      $display("end=[%s]", uvm_dpi_get_next_arg_c(0));
    end
  end
endmodule
