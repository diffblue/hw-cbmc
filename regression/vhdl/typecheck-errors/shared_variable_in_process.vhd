-- IEEE 1076-2008 6.4.2.4: variables declared immediately within
-- subprograms and processes shall not be shared variables.
entity shared_variable_in_process is
  port(a : in bit);
end;
architecture rtl of shared_variable_in_process is
begin
  process(a)
    shared variable v : bit; -- illegal: shared variable in a process
  begin
    v := a;
  end process;
end;
