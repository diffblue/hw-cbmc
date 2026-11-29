-- IEEE 1076-2008 11.3: "If a label appears at the end of a process
-- statement, it shall repeat the process label."
entity end_name_process is
  port(a : in bit; o : out bit);
end;
architecture rtl of end_name_process is
begin
  p1: process(a)
  begin
    o <= a;
  end process p2; -- illegal: does not repeat p1
end;
